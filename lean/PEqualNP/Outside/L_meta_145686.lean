import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145686_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [10, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 9]⟩], 14⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145686_aux

theorem PEqualNP.Outside.L_meta_145686 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408462888474181751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_145686_aux.witness, PEqualNP.Outside.L_meta_145686_aux.basis, by decide, ?_⟩
  decide +kernel
