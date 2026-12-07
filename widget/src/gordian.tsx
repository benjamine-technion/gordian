import * as React from 'react';
import { matrix, lusolve } from 'mathjs';

type GraphType = {
    "vnum": number,
    "adjList": Array<Array<number>>,
    "outer": Array<number>,
    "path": Array<number>
};

const knotColor = "var(--vscode-editor-foreground, currentColor)";
const backgroundColor = "var(--vscode-editor-background, white)";

export default function ({graph, weave}: {graph: GraphType, weave: Array<number>}) {
    var vPositions = new Array(graph.vnum).fill({ "x": 0.0, "y": 0.0 });
    if (graph.vnum > 1) {
        for (var i = 0; i < graph.outer.length; i++) {
            vPositions[graph.outer[i]]["x"] = 180 * (1 + (0.85 * Math.cos((2 * Math.PI * i) / graph.outer.length)));
            vPositions[graph.outer[i]]["y"] = 180 * (1 - (0.85 * Math.sin((2 * Math.PI * i) / graph.outer.length)));
        }
    }

    return (
        <div
            style={{
                width: '360px',
                height: '360px',
                border: '1px solid rgba(100, 100, 100, 0.2)',
            }}
        >
                {
                    graph.vnum === 1 ?
                    // The Unknot, a special case
                    <svg width="360" height="360" xmlns="http://www.w3.org/2000/svg">
                        <circle
                            cx="180" cy="180" r="150"
                            stroke={knotColor}
                            fill="none"
                            stroke-width="9" />
                    </svg> :
                    JSON.stringify(graph.adjList)
                }
            
        </div>
    )
}