"use strict";
// Keep all navigation and content usable without JavaScript.
const anchors = Array.from(document.querySelectorAll("aside nav a"));
const sections = anchors.map(link => document.querySelector(link.hash));
function highlight() {
  let current = 0;
  sections.forEach((section, i) => {
    if (section.getBoundingClientRect().top <= 100) current = i;
  });
  if (window.innerHeight + window.scrollY >= document.body.scrollHeight - 3) {
    current = sections.length - 1;
  }
  anchors.forEach((link, i) => {
    if (i === current) link.setAttribute("aria-current", "location");
    else link.removeAttribute("aria-current");
  });
}
if (anchors.length) {
  highlight();
  window.addEventListener("scroll", highlight, {passive: true});
}
document.querySelectorAll("pre.sh").forEach(pre => {
  const box = document.createElement("div");
  box.className = "command";
  const controls = document.createElement("div");
  const button = document.createElement("button");
  button.type = "button";
  button.textContent = "Copy";
  button.setAttribute("aria-live", "polite");
  controls.append("Terminal", button);
  pre.before(box);
  box.append(controls, pre);
  button.addEventListener("click", async () => {
    try {
      await navigator.clipboard.writeText(pre.innerText);
      button.textContent = "Copied";
    } catch {
      const range = document.createRange();
      range.selectNodeContents(pre);
      window.getSelection().removeAllRanges();
      window.getSelection().addRange(range);
      button.textContent = "Selected · ⌘/Ctrl+C";
    }
    window.setTimeout(() => {button.textContent = "Copy";}, 2500);
  });
});
