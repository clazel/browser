# TodoMVC, seven builds (phase-7.md item 7.20)

Upstream: https://github.com/tastejs/todomvc/tree/ff43b02e59dfa604386bb382034b2cd07c2bcd8a/examples
Commit: ff43b02e59dfa604386bb382034b2cd07c2bcd8a
License: MIT (`LICENSE.md`, copied unchanged from `license.md` at the root
of tastejs/todomvc at that commit: "Everything in this repo is MIT License
unless otherwise specified"). Each framework bundled into a build is MIT as
well, as listed below.

Each directory is the example's built output, copied byte for byte from
raw.githubusercontent.com at the commit, with the paths flattened as shown.
Nothing was rebuilt, minified or edited: what runs is what the TodoMVC site
serves. Source maps were left out.

| Directory | Upstream files | What is bundled, and its licence |
|-----------|----------------|----------------------------------|
| `javascript-es5/` | `examples/javascript-es5/dist/*` | No framework: the TodoMVC team's own ES5 code (MIT). |
| `mithril/` | `examples/mithril/index.html`, `js/**`, and the three `node_modules` files the page loads (`mithril/mithril.js`, `todomvc-app-css/index.css`, `todomvc-common/{base.css,base.js}`) | Mithril 0.2.x (`package.json`: `~0.2.0`), MIT. |
| `preact/` | `examples/preact/dist/*` | Preact 10 (`^10.29.1`) and classnames, both MIT, bundled by rollup into `app.js`. |
| `react/` | `examples/react/dist/{index.html,app.bundle.js,app.bundle.js.LICENSE.txt,app.css,base.js}` | React 19 and React DOM (`^19.2.5`), React Router (`^7.14.2`), classnames: all MIT; `app.bundle.js.LICENSE.txt` carries their notices. |
| `vue/` | `examples/vue/dist/{index.html,base.js,assets/*}` | Vue 3 (`^3.5.33`) and Vue Router (`^4.5.1`), both MIT. The favicon was left out. |
| `svelte/` | `examples/svelte/dist/{index.html,base.js,assets/*}` | Svelte 5 (`^5.55.5`), MIT. |
| `jquery/` | `examples/jquery/dist/*` | jQuery 3.6.4, Handlebars 4.7.8, Director 1.2.2: all MIT (each file's header names it). |

Every build's `base.js` is `todomvc-common`'s, which asks for
`learn.json` with `XMLHttpRequest` to draw the site's sidebar. The page
runs without it: the renderer reports it as an uncaught `ReferenceError`
(XHR is another agent's work in phase 7, and nothing here stubs it).

The test (`tests/fixture_sites.rs`) serves these files unchanged, adding
only its probe's two `script` elements before `</body>`.
