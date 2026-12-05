import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148400_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148400_aux

theorem PEqualNP.Outside.L_meta_148400 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445883091680489712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148400_aux.witness, PEqualNP.Outside.L_meta_148400_aux.basis, by decide, ?_⟩
  decide +kernel
