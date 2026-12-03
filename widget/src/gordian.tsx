import * as React from 'react';

type GraphType = {
    "vnum": number,
    "edges": Array<Array<number>>,
    "outer": Array<number>
}

export default function ({graph}: {graph: GraphType}) {
    return (
        <div
            style={{
                height: '200px',
                display: 'inline-flex',
                minWidth: '50px',
                border: '1px solid rgba(100, 100, 100, 0.2)',
            }}    
        >
            {JSON.stringify(graph.vnum)}
            <br/>
            {JSON.stringify(graph.edges)}
            <br/>
            {JSON.stringify(graph.outer)}
        </div>
    )
}