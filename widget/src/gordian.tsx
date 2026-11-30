import * as React from 'react';

export default function ({pd}: {pd: Array<Array<any>>}) {
    return (
        <div
            style={{
                height: '200px',
                display: 'inline-flex',
                minWidth: '50px',
                border: '1px solid rgba(100, 100, 100, 0.2)',
            }}    
        >
            {JSON.stringify(pd.map(entry => entry.flat(2)))}
        </div>
    )
}