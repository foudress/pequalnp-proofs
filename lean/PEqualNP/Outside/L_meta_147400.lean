import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147400_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147400_aux

theorem PEqualNP.Outside.L_meta_147400 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374910782895868928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147400_aux.witness, PEqualNP.Outside.L_meta_147400_aux.basis, by decide, ?_⟩
  decide +kernel
