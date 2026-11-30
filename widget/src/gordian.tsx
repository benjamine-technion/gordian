import * as React from 'react';

type Crossing = {"a": number, "b": number, "c": number, "d": number}
type PropType = {
    "crossings": Array<Crossing>
}

export default function ({pd}: {pd: PropType}) {
    return (
        <div
            style={{
                height: '200px',
                display: 'inline-flex',
                minWidth: '50px',
                border: '1px solid rgba(100, 100, 100, 0.2)',
            }}    
        >
            {JSON.stringify(pd.crossings)}
        </div>
    )
}