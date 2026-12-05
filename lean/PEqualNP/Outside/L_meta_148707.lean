import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148707_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148707_aux

theorem PEqualNP.Outside.L_meta_148707 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432387754412212224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_148707_aux.witness, PEqualNP.Outside.L_meta_148707_aux.basis, by decide, ?_⟩
  decide +kernel
