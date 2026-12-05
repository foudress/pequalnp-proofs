import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166245_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [10, 1]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166245_aux

theorem PEqualNP.Outside.L_meta_166245 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073118997708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166245_aux.witness, PEqualNP.Outside.L_meta_166245_aux.basis, by decide, ?_⟩
  decide +kernel
