import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150449_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150449_aux

theorem PEqualNP.Outside.L_meta_150449 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8575040609486678528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150449_aux.witness, PEqualNP.Outside.L_meta_150449_aux.basis, by decide, ?_⟩
  decide +kernel
