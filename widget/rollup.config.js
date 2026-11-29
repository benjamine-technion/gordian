import typescript from '@rollup/plugin-typescript';
import { nodeResolve } from '@rollup/plugin-node-resolve';
import commonjs from '@rollup/plugin-commonjs';
import replace from '@rollup/plugin-replace';
import terser from '@rollup/plugin-terser';

const production = process.env.NODE_ENV === 'production';

export default {
  input: ['src/gordian.tsx'],
  output: {
    dir: '../.lake/build/js',
    format: 'es',
    sourcemap: !production && 'inline',
  },
  external: ['react', 'react-dom', 'react/jsx-runtime', '@leanprover/infoview'],
  plugins: [
    typescript({ tsconfig: './tsconfig.json', outputToFilesystem: false }),
    nodeResolve({ browser: true }),
    replace({
      'process.env.NODE_ENV': JSON.stringify(production ? 'production' : 'development'),
      preventAssignment: true,
    }),
    commonjs(),
    production && terser(),
  ],
};