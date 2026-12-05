import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141461_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [1, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141461_aux

theorem PEqualNP.Outside.L_meta_141461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838113389422365696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_141461_aux.witness, PEqualNP.Outside.L_meta_141461_aux.basis, by decide, ?_⟩
  decide +kernel
