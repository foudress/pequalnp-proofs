import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165936_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [11, 7]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165936_aux

theorem PEqualNP.Outside.L_meta_165936 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445242145120627200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165936_aux.witness, PEqualNP.Outside.L_meta_165936_aux.basis, by decide, ?_⟩
  decide +kernel
