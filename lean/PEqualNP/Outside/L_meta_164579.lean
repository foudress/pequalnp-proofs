import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164579_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164579_aux

theorem PEqualNP.Outside.L_meta_164579 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675837813137342463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164579_aux.witness, PEqualNP.Outside.L_meta_164579_aux.basis, by decide, ?_⟩
  decide +kernel
