import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148521_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148521_aux

theorem PEqualNP.Outside.L_meta_148521 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18426759044224563384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148521_aux.witness, PEqualNP.Outside.L_meta_148521_aux.basis, by decide, ?_⟩
  decide +kernel
