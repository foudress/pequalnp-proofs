import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141300_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [1, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141300_aux

theorem PEqualNP.Outside.L_meta_141300 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258966854656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141300_aux.witness, PEqualNP.Outside.L_meta_141300_aux.basis, by decide, ?_⟩
  decide +kernel
