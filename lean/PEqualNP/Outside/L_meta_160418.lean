import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160418_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160418_aux

theorem PEqualNP.Outside.L_meta_160418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743730112147375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_160418_aux.witness, PEqualNP.Outside.L_meta_160418_aux.basis, by decide, ?_⟩
  decide +kernel
