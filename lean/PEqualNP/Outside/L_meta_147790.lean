import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147790_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147790_aux

theorem PEqualNP.Outside.L_meta_147790 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (144689176095227904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147790_aux.witness, PEqualNP.Outside.L_meta_147790_aux.basis, by decide, ?_⟩
  decide +kernel
