// The runner's testharnessreport.js (tests/conformance_wpt_storage.rs). WPT
// lets each browser supply this file; this one turns the harness's output to
// the page off and, when the harness completes, navigates the page to
// /clazel-report with every result in the query: "harness<TAB>status<TAB>
// message", "count<TAB>passed<TAB>not passed", then one line for each
// subtest, "test<TAB>status<TAB>name: message".
// The navigation is a `Navigate` to the kernel, which fetches the URL from
// the runner's network: the results leave the page the way a page's data
// can, through the kernel.
setup({ output: false });
var __clazel_results = "";
function __clazel_text(v) {
  var s = v === null || v === undefined ? "" : String(v);
  return s.length > 200 ? s.substring(0, 200) + "..." : s;
}
// Percent-encoding of the UTF-8 of each code unit (a lone surrogate becomes
// three bytes the runner decodes as U+FFFD): encodeURIComponent, which the
// engine does not have yet, over the characters a result can hold.
function __clazel_escape(s) {
  var hex = "0123456789ABCDEF";
  var out = [];
  function byte(b) {
    out.push("%" + hex.charAt(b >> 4) + hex.charAt(b & 15));
  }
  for (var i = 0; i < s.length; i++) {
    var c = s.charCodeAt(i);
    if ((c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) ||
        c === 45 || c === 46 || c === 95 || c === 126) {
      out.push(s.charAt(i));
    } else if (c < 128) {
      byte(c);
    } else if (c < 2048) {
      byte(192 | (c >> 6));
      byte(128 | (c & 63));
    } else {
      byte(224 | (c >> 12));
      byte(128 | ((c >> 6) & 63));
      byte(128 | (c & 63));
    }
  }
  return out.join("");
}
add_result_callback(function (test) {
  __clazel_results += "test\t" + test.status + "\t" + __clazel_text(test.name) +
    ": " + __clazel_text(test.message) + "\n";
});
add_completion_callback(function (tests, status) {
  var passed = 0;
  for (var i = 0; i < tests.length; i++) {
    if (tests[i].status === 0) {
      passed++;
    }
  }
  var head = "harness\t" + status.status + "\t" + __clazel_text(status.message) +
    "\ncount\t" + passed + "\t" + (tests.length - passed) + "\n";
  // The runner's server reads a request head of up to 64 KiB: the lines
  // past that are cut (the counts come first, so they are not).
  var query = __clazel_escape(head + __clazel_results);
  if (query.length > 60000) {
    query = query.substring(0, 60000);
    var cut = query.lastIndexOf("%0A");
    query = query.substring(0, cut < 0 ? 0 : cut);
  }
  location.href = "/clazel-report?" + query;
});
