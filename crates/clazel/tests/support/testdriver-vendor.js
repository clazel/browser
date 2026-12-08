// The runner's testdriver-vendor.js (tests/conformance_wpt_storage.rs). WPT
// lets each browser supply this file, as the backend of testdriver.js; this
// runner has no WebDriver, so it implements only what the cookie tests call,
// in the page:
// - delete_all_cookies: every cookie the page can read (document.cookie) is
//   expired, for the page's path and each path above it, host-only and with
//   the page's host as its Domain. Each test page runs in a fresh kernel, so
//   the jar holds only what the page set; a cookie the page cannot read
//   (HttpOnly, or another path) is not deleted (listed with the reasons in
//   the runner).
// Every other method keeps testdriver.js's "not implemented" error.
window.test_driver_internal.in_automation = true;
window.test_driver_internal.delete_all_cookies = function () {
  var expired = "=; expires=Thu, 01 Jan 1970 00:00:00 GMT";
  var paths = ["/"];
  var parts = location.pathname.split("/");
  var p = "";
  for (var i = 1; i < parts.length; i++) {
    p += "/" + parts[i];
    paths.push(p);
  }
  var entries = document.cookie.split(";");
  for (var j = 0; j < entries.length; j++) {
    var entry = entries[j].trim();
    if (entry === "") {
      continue;
    }
    var eq = entry.indexOf("=");
    var name = eq < 0 ? "" : entry.substring(0, eq);
    for (var k = 0; k < paths.length; k++) {
      document.cookie = name + expired + "; path=" + paths[k];
      document.cookie = name + expired + "; path=" + paths[k] + "; domain=" + location.hostname;
    }
  }
  return Promise.resolve();
};
