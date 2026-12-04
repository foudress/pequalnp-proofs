import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146677_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146677_aux

theorem PEqualNP.Outside.L_meta_146677 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1663823975410507551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146677_aux.witness, PEqualNP.Outside.L_meta_146677_aux.basis, by decide, ?_⟩
  decide +kernel
