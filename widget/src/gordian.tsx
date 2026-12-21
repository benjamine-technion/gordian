import React from 'react';
import * as mathjs from 'mathjs';

type Point = { x: number, y: number }
type Weight = (u: number, v: number) => number;

type GraphType = {
    "vnum": number,
    "adjList": Array<Array<number>>,
    "outer": Array<number>,
    "paths": Array<Array<number>>
};

const knotColor = "var(--vscode-editor-foreground, currentColor)";
const backgroundColor = "var(--vscode-editor-background, white)";

function weightedTutte (graph: GraphType, weight: Weight = () => 1): Array<Point> {
    const pos: Array<Point> = Array.from({ length: graph.vnum }, () => ({ x: 0, y: 0 }));
    graph.outer.forEach((v, i) => {
        const t = (2 * Math.PI * i) / graph.outer.length;
        pos[v] = { x: 180 * (1 + 0.85 * Math.cos(t)), y: 180 * (1 - 0.85 * Math.sin(t)) };
    });

    const outerSet = new Set(graph.outer);
    const innerVerts = [...Array(graph.vnum).keys()].filter(v => !outerSet.has(v));
    const idxMap = new Map(innerVerts.map((v, i) => [v, i])); // vertex number to matrix row
    const m = innerVerts.length;

    const laplacian: number[][] = Array.from({ length: m }, () => new Array(m).fill(0));
    const bx = new Array(m).fill(0), by = new Array(m).fill(0);

    innerVerts.forEach((v, i) => {
        for (const u of graph.adjList[v]) {
            const w = weight(v, u);
            laplacian[i][i] += w;
            if (outerSet.has(u)) { bx[i] += w * pos[u].x; by[i] += w * pos[u].y; }
            else laplacian[i][idxMap.get(u)!] -= w;
        }
    });

    const vx = mathjs.lusolve(laplacian, bx) as number[][];
    const vy = mathjs.lusolve(laplacian, by) as number[][];
    innerVerts.forEach((v, i) => { pos[v] = { x: vx[i][0], y: vy[i][0] }; });
    return pos;
}

function relaxedTutte (graph: GraphType, iterations = 8, p = 1): Array<Point> {
    let pos = weightedTutte(graph);
    for (let k = 0; k < iterations; k++) {
        const prev = pos;
        pos = weightedTutte(graph, (u, v) => Math.max(dist(prev[u], prev[v]), 1e-3) ** p);
    }
    return pos;
}

const dist = (a: Point, b: Point) => Math.hypot(a.x - b.x, a.y - b.y);

function catmullRom (path: Array<Point>, alpha = 0.5): Array<[Point, Point, Point, Point]> {
    const n = path.length;
    const at = (i: number) => path[((i % n) + n) % n];
    const pathPieces: Array<[Point, Point, Point, Point]> = [];

    for (let i = 0; i < n; i++) {
        const p0 = at(i - 1), p1 = at(i), p2 = at(i + 1), p3 = at(i + 2);

        const d1 = Math.max(dist(p0, p1) ** alpha, 1e-6);
        const d2 = Math.max(dist(p1, p2) ** alpha, 1e-6);
        const d3 = Math.max(dist(p2, p3) ** alpha, 1e-6);

        const c1: Point = {
            x: (d1 * d1 * p2.x - d2 * d2 * p0.x + (2 * d1 * d1 + 3 * d1 * d2 + d2 * d2) * p1.x) / (3 * d1 * (d1 + d2)),
            y: (d1 * d1 * p2.y - d2 * d2 * p0.y + (2 * d1 * d1 + 3 * d1 * d2 + d2 * d2) * p1.y) / (3 * d1 * (d1 + d2)),
        };
        const c2: Point = {
            x: (d3 * d3 * p1.x - d2 * d2 * p3.x + (2 * d3 * d3 + 3 * d3 * d2 + d2 * d2) * p2.x) / (3 * d3 * (d3 + d2)),
            y: (d3 * d3 * p1.y - d2 * d2 * p3.y + (2 * d3 * d3 + 3 * d3 * d2 + d2 * d2) * p2.y) / (3 * d3 * (d3 + d2)),
        };
        pathPieces.push([p1, c1, c2, p2]);
    }

    return pathPieces;
}

function pathToSVG (pathPieces: Array<[Point, Point, Point, Point]>, close = true) {
    return pathPieces.map(([a, b, c, d], k) =>
        `${k === 0 ? `M ${a.x} ${a.y} ` : ' '}C ${b.x} ${b.y}, ${c.x} ${c.y}, ${d.x} ${d.y}`
    ).join('') + (close ? ' Z' : '');
}

/** An info box below the drawing, styled like ProofWidgets' graph details box. */
function InfoBox ({ children }: { children: React.ReactNode }) {
    return (
        <div className="pa1 ba bw1" style={{ width: '360px', boxSizing: 'border-box' }}>
            {children}
        </div>
    );
}

/** A button matching the InfoView's background and text colors, highlighted on hover. */
function ThemedButton ({ onClick, children }: { onClick: () => void, children: React.ReactNode }) {
    const [hover, setHover] = React.useState(false);
    return (
        <button
            onClick={onClick}
            onMouseEnter={() => setHover(true)}
            onMouseLeave={() => setHover(false)}
            style={{
                color: knotColor,
                background: hover
                    ? "var(--vscode-toolbar-hoverBackground, rgba(128, 128, 128, 0.2))"
                    : backgroundColor,
                border: `1px solid ${knotColor}`,
                borderRadius: '2px',
                padding: '0 6px',
                font: 'inherit',
                cursor: 'pointer',
            }}
        >
            {children}
        </button>
    );
}

/** A color (0, 1 or 2) per strand, or null/undefined if the link isn't 3-colorable. */
type Coloring = Array<number> | null | undefined;

/**
 * Display colors for the 3-coloring's colors 0, 1 and 2: red, green and blue.
 * These are VS Code's chart colors, so they follow the editor theme; the hex values are fallbacks.
 */
const palette = [
    "var(--vscode-charts-red, #e74c3c)",
    "var(--vscode-charts-green, #2ecc71)",
    "var(--vscode-charts-blue, #3498db)",
];

/** Text describing the link's 3-colorability, and a 3-coloring if there is one. */
function ColoringInfo ({ coloring, showColors, toggleColors }:
    { coloring: Coloring, showColors: boolean, toggleColors: () => void }) {
    return (
        <div>
            Tricolorable?: {!coloring ? "No" : "Yes"}
            {!!coloring && <>
                {' '}
                <ThemedButton onClick={toggleColors}>
                    {showColors ? "Hide coloring" : "Show coloring"}
                </ThemedButton>
            </>}
        </div>
    );
}

function SvgFrame ({ children, info }: { children: React.ReactNode, info: React.ReactNode }) {
    return (
        <div>
            <div
                style={{
                    width: '360px',
                    height: '360px',
                    border: '1px solid rgba(100, 100, 100, 0.2)',
                }}
            >
                <svg width="360" height="360" xmlns="http://www.w3.org/2000/svg">
                    {children}
                </svg>
            </div>
            <InfoBox>{info}</InfoBox>
        </div>
    );
}

export default function ({graph, coloring}: {graph: GraphType, coloring?: Coloring}) {
    const [showColors, setShowColors] = React.useState(false);
    const info = <ColoringInfo
        coloring={coloring}
        showColors={showColors}
        toggleColors={() => setShowColors(s => !s)}
    />;
    if (graph.vnum <= 1) {
        return (
            // The Unknot, a special case
            <SvgFrame info={info}>
                <circle
                    cx="180" cy="180" r="150"
                    stroke={knotColor}
                    fill="none"
                    strokeWidth="2"
                />
            </SvgFrame>
        )
    }
    else {
        const vPositions = relaxedTutte(graph);
        const n = (graph.vnum - 1) / 8; // crossing count
        const drawPaths: string[] = [];
        // each piece of a path, with the strand it belongs to (for coloring)
        const strandPieces: { d: string, strand: number }[] = [];
        const overpasses: { pieces: [Point, Point, Point, Point][], strand: number }[] = [];
        // strand midpoints are vertices 5n to 7n-1
        const strandOf = (midVertex: number) => midVertex - 5 * n;

        graph.paths.forEach(path => {
            const catmullRomPath = catmullRom(path.map(num => vPositions[num]))
            drawPaths.push(pathToSVG(catmullRomPath));

            // a path is made of blocks [midpoint, incoming dart, crossing, outgoing dart],
            // and piece i runs from vertex i to vertex i + 1: so the first two pieces of a block
            // belong to its midpoint's strand, and the last two to the next block's midpoint's strand
            catmullRomPath.forEach((piece, i) => {
                const block = 4 * Math.floor(i / 4);
                const mid = i % 4 < 2 ? path[block] : path[(block + 4) % path.length];
                strandPieces.push({ d: pathToSVG([piece], false), strand: strandOf(mid) });
            });

            for (let k = 0; 4 * k < path.length; k++) {
                const slot = (path[4 * k + 1] - n) % 4; // slot belongs to incoming dart
                // both strands of an overpass have the same color, so the incoming one is used
                if (slot % 2 === 1) overpasses.push({
                    pieces: catmullRomPath.slice(4 * k + 1, 4 * k + 3),
                    strand: strandOf(path[4 * k]),
                });
            }
        });

        const colored = showColors && !!coloring;
        const strandColor = (strand: number) => colored ? palette[coloring![strand]] : knotColor;

        return (
            <SvgFrame info={info}>
                {colored
                    ? strandPieces.map((sp, k) => (
                        <path
                            key={k}
                            d={sp.d}
                            stroke={strandColor(sp.strand)}
                            fill="none"
                            strokeWidth="2"
                            strokeLinecap="round"
                        />
                    ))
                    : drawPaths.map((p, k) => (
                        <path
                            key={k}
                            d={p}
                            stroke={knotColor}
                            fill="none"
                            strokeWidth="2"
                        />
                    ))}
                {overpasses.map((op, k) => (
                    <React.Fragment key={k}>
                        <path
                            d={pathToSVG(op.pieces, false)}
                            stroke={backgroundColor}
                            fill="none"
                            strokeWidth="12"
                        />
                        <path
                            d={pathToSVG(op.pieces, false)}
                            stroke={strandColor(op.strand)}
                            fill="none"
                            strokeWidth="2"
                            strokeLinecap="round"
                        />
                    </React.Fragment>
                ))}
            </SvgFrame>
        )
    }
}