// The site module of the Wikipedia-shaped fixture (MediaWiki's
// `MediaWiki:Common.js` is loaded as the `site` module): written for this
// project (MIT, as the repository). It does what such scripts commonly do:
// reads the page's config, marks external links, and adds a class once
// the page is ready.
mw.loader.implement('site', function () {
	'use strict';
	var title = mw.config.get('wgTitle');
	var links = document.querySelectorAll('#mw-content-text a[href]');
	for (var i = 0; i < links.length; i++) {
		var href = links[i].getAttribute('href');
		if (/^https?:/.test(href) && links[i].hostname !== location.hostname) {
			links[i].classList.add('external');
		}
	}
	var cats = mw.config.get('wgCategories', []);
	document.body.setAttribute('data-categories', String(cats.length));
	document.documentElement.classList.add('site-ready');
	mw.hook('wikipage.content').fire(document.getElementById('mw-content-text'), title);
});
