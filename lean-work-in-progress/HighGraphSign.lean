import HighGraphDataCheck
namespace ChernFive
def highRowSignEven (g : HighGraphRow) : Bool :=
  decide ((g.traces.sum+(g.edges.map (fun e=>e.2.2)).sum+g.kinds.length)%2=0)
end ChernFive
