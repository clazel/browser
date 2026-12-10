# The HN-shaped item page (phase-7.md item 7.20)

Origin: written for this project. License: MIT, as the repository.

`index.html` is a discussion page shaped like the link aggregator's item
pages (quirks mode, nested tables, `tr.athing.comtr` rows whose `td.ind`
carries an `indent` attribute, a `span.comhead` with the author and an
`a.togg` toggle), and `hn.js` is a collapse script written from the
behaviour, not copied: collapsing a comment hides the rows under it, and its
toggle then reads `[N more]`, N counting the comment and its replies;
expanding it shows them again, except under a reply that is itself still
collapsed. Every name and remark is invented, and nothing is copied from
the real site, its sheet or its script (they are Y Combinator's and their
users').

`site.css` is a copy of `tests/fixtures/hn/site.css` (phase 5's fixture,
written for this project: see its README), so this page lays out as that
one does.
