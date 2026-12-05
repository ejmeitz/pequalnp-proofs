import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147806_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [0, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_147806_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_147806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11721219096453980842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_147806_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_147806_aux.wit], by decide, by decide +kernel⟩
