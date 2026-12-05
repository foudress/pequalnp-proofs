import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148408_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148408_aux

theorem PEqualNP.Outside.L_meta_148408 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757676738239385037 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_148408_aux.witness, PEqualNP.Outside.L_meta_148408_aux.basis, by decide, ?_⟩
  decide +kernel
