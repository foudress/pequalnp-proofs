import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148170_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148170_aux

theorem PEqualNP.Outside.L_meta_148170 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650207199297535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148170_aux.witness, PEqualNP.Outside.L_meta_148170_aux.basis, by decide, ?_⟩
  decide +kernel
