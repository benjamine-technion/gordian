import React from 'react';
import * as mathjs from 'mathjs';

type Point = { x: number, y: number }

type GraphType = {
    "vnum": number,
    "adjList": Array<Array<number>>,
    "outer": Array<number>,
    "path": Array<number>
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

function catmullRom (path: Array<Point>, alpha = 0.5) {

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

export default function ({graph, weave}: {graph: GraphType, weave: Array<number>}) {
    if (graph.vnum <= 1) {
        return (
            // The Unknot, a special case
            <SvgFrame>
                <circle
                    cx="180" cy="180" r="150"
                    stroke={knotColor}
                    fill="none"
                    stroke-width="9"
                />
            </SvgFrame>
        )
    }
    else {
        const vPositions = tutte(graph);

        return (
            <SvgFrame>
                {vPositions.map(
                    (pos, k) => <circle
                        key={k}
                        cx={pos.x.toString()}
                        cy={pos.y.toString()}
                        r="10"
                        stroke={knotColor}
                        fill={knotColor}
                        stroke-width="5"
                    />
                )}
            </SvgFrame>
        )
    }
}