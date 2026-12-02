import * as React from 'react';

type Crossing = {"a": number, "b": number, "c": number, "d": number}

export default function ({pd, faces}: {pd: Array<Crossing>, faces: Array<Array<number>>}) {
    return (
        <div
            style={{
                height: '200px',
                display: 'inline-flex',
                minWidth: '50px',
                border: '1px solid rgba(100, 100, 100, 0.2)',
            }}    
        >
            {JSON.stringify(pd)}
            {JSON.stringify(faces)}
        </div>
    )
}