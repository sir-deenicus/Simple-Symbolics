var currentTip = null;
var currentTipElement = null;

function hideTip(evt, name, unique)
{
  var el = document.getElementById(name);
  el.style.display = "none";
  currentTip = null;
}

function hideUsingEsc(e)
{
  hideTip(e, currentTipElement, currentTip);
}

function showTip(evt, name, unique, owner)
{
    document.onkeydown = hideUsingEsc;
    if (currentTip == unique) return;
    currentTip = unique;
    currentTipElement = name;

    // Get mouse coordinates
    var posx = evt.clientX; //evt.pageX || evt.clientX + window.scrollX;
    var posy = evt.clientY;// evt.pageY || evt.clientY + window.scrollY;
    var offset = 15;
    var el = document.getElementById(name);
    el.style.position = "fixed";
    el.style.left = posx + "px";
    el.style.top = (posy + offset) + "px";
    el.style.display = "block";

    const maxWidth = document.documentElement.clientWidth - posx - 16; 

    maxWidth = Math.min(maxWidth, 600);
    
    el.style.maxWidth = `${maxWidth}px`;

    const rect = el.getBoundingClientRect();
    if(rect.bottom > window.innerHeight) {
        posy = posy - el.clientHeight - offset;
        el.style.top = `${y}px`;
    }
}