import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148708_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148708_aux

theorem PEqualNP.Outside.L_meta_148708 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432670105827409868 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148708_aux.witness, PEqualNP.Outside.L_meta_148708_aux.basis, by decide, ?_⟩
  decide +kernel
