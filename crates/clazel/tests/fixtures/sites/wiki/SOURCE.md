# The Wikipedia-shaped page (phase-7.md item 7.20)

Origin: written for this project. License: MIT, as the repository.

An article page shaped like a MediaWiki page view, with the same script
shapes, and no MediaWiki code: MediaWiki is GPL-2.0-or-later, so none of
its JavaScript is vendored, and the article, its wiki ("Openpedia") and its
references are invented. Nothing uses Wikipedia's name, marks or text.

- `index.html`: `html.client-nojs` swapped to `client-js` by an inline head
  script that also reads `document.cookie`; the `RLCONF`, `RLSTATE`,
  `RLPAGEMODULES` globals and `RLQ` queue pushes of ResourceLoader's page
  output; an `async` startup script; an infobox, a table of contents with
  MediaWiki's checkbox toggle markup (`#toc`, `.toctogglecheckbox`,
  `.toctogglelabel`), section headings with `mw-headline` spans and edit
  links, a reference list and category links.
- `startup.js`: a small loader written from ResourceLoader's described
  behaviour: `mw.config`, `mw.hook`, `mw.storage` (localStorage in
  `try`), `mw.loader` (`register`, `state`, `impl`, `implement`, `load`,
  `using`), loading file modules by inserting `script` elements, then
  draining `RLQ`.
- `site.js` and `toc.js`: the `site` and `mediawiki.toc` modules. The table
  of contents' collapsed state is kept in localStorage
  (`mwclient-hidetoc`), so it survives a reload.
- `skin.css`: a plain skin.

The test checks that the page's scripts run without an uncaught exception,
that the table of contents collapses, and that it is still collapsed after
a reload.
