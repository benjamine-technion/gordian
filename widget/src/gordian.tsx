import React from 'react';
import * as mathjs from 'mathjs';

type Point = { x: number, y: number }

type GraphType = {
    "vnum": number,
    "adjList": Array<Array<number>>,
    "outer": Array<number>,
    "paths": Array<Array<number>>
};

const knotColor = "var(--vscode-editor-foreground, currentColor)";
const backgroundColor = "var(--vscode-editor-background, white)";

function tutte (graph: GraphType): Array<Point> {
    const tuttePos: Array<Point> = Array.from({ length: graph.vnum }, () => ({ x: 0, y: 0 }));
    for (var i = 0; i < graph.outer.length; i++) {
        tuttePos[graph.outer[i]].x = 180 * (1 + (0.85 * Math.cos((2 * Math.PI * i) / graph.outer.length)));
        tuttePos[graph.outer[i]].y = 180 * (1 - (0.85 * Math.sin((2 * Math.PI * i) / graph.outer.length)));
    }

    const n = graph.vnum - graph.outer.length;
    const laplacian = mathjs.matrix(mathjs.zeros(n, n));

    const outerSet = new Set(graph.outer);
    const innerVerts = [...Array(graph.vnum).keys()].filter(v => !outerSet.has(v));

    for (var i = 0; i < innerVerts.length; i++) {
        for (var j = 0; j < innerVerts.length; j++) {
            if (i === j) {
                laplacian.set([i, j], graph.adjList[innerVerts[i]].length);
            }
            else if (graph.adjList[innerVerts[i]].includes(innerVerts[j])) {
                laplacian.set([i, j], -1);
            }
        }
    }

    const bx = innerVerts.map(v => graph.adjList[v].filter(u => outerSet.has(u)).reduce((s, u) => s + tuttePos[u].x, 0));
    const by = innerVerts.map(v => graph.adjList[v].filter(u => outerSet.has(u)).reduce((s, u) => s + tuttePos[u].y, 0));
    
    const vx = mathjs.lusolve(laplacian, bx);
    const vy = mathjs.lusolve(laplacian, by);

    for (var i = 0; i < innerVerts.length; i++) {
        tuttePos[innerVerts[i]].x = vx.get([i, 0]);
        tuttePos[innerVerts[i]].y = vy.get([i, 0]);
    }

    return tuttePos;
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

function SvgFrame ({ children }: { children: React.ReactNode }) {
    return (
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
    );
}

export default function ({graph}: {graph: GraphType}) {
    if (graph.vnum <= 1) {
        return (
            // The Unknot, a special case
            <SvgFrame>
                <circle
                    cx="180" cy="180" r="150"
                    stroke={knotColor}
                    fill="none"
                    strokeWidth="5"
                />
            </SvgFrame>
        )
    }
    else {
        const vPositions = tutte(graph);
        const n = (graph.vnum - 1) / 8; // crossing count
        const drawPaths: string[] = [];
        const overpasses: [Point, Point, Point, Point][][] = [];

        graph.paths.forEach(path => {
            const catmullRomPath = catmullRom(path.map(num => vPositions[num]))
            drawPaths.push(pathToSVG(catmullRomPath));
            
            for (let k = 0; 4 * k < path.length; k++) {
                const slot = (path[4 * k + 1] - n) % 4; // slot belongs to incoming dart
                if (slot % 2 === 1) overpasses.push(catmullRomPath.slice(4 * k + 1, 4 * k + 3));
            }
        });
        

        return (
            <SvgFrame>
                {drawPaths.map((p, k) => (
                    <path
                        key={k}
                        d={p}
                        stroke={knotColor}
                        fill="none"
                        strokeWidth="5"
                    />
                ))}
                {overpasses.map((op, k) => (
                    <React.Fragment key={k}>
                        <path
                            d={pathToSVG(op, false)}
                            stroke={backgroundColor}
                            fill="none"
                            strokeWidth="15"
                        />
                        <path
                            d={pathToSVG(op, false)}
                            stroke={knotColor}
                            fill="none"
                            strokeWidth="5"
                        />
                    </React.Fragment>
                ))}
            </SvgFrame>
        )
    }
}