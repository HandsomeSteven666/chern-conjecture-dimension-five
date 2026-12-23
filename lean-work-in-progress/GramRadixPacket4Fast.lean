import GramRadixPacket4Data
namespace ChernFive.GramRadixPacket4
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checkedFast : sparseRadixProductCheckFast bases capX capY origX origY aggX aggY result=true := by rfl
#print axioms checkedFast
end ChernFive.GramRadixPacket4
