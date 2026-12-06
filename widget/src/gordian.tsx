import * as React from 'react';
import { matrix, lusolve } from 'mathjs';

type GraphType = {
    "vnum": number,
    "edges": Array<Array<number>>,
    "outer": Array<number>,
    "path": Array<number>
}

const knotColor = "var(--vscode-editor-foreground, currentColor)"
const backgroundColor = "var(--vscode-editor-background, white)"

export default function ({graph, weave}: {graph: GraphType, weave: Array<number>}) {
    return (
        <div
            style={{
                width: '360px',
                height: '360px',
                border: '1px solid rgba(100, 100, 100, 0.2)',
            }}
        >
            <svg width="360" height="360" xmlns="http://www.w3.org/2000/svg">
                {
                    graph.vnum === 1 ?
                    // The Unknot, a special case
                    <circle
                        cx="180" cy="180" r="150"
                        stroke={knotColor}
                        fill="none"
                        stroke-width="9" /> :
                    <circle
                        cx="180" cy="180" r="150"
                        stroke={knotColor}
                        fill="green"
                        stroke-width="9" />
                }
            </svg>
        </div>
    )
}