import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169095_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169095_aux

theorem PEqualNP.Outside.L_meta_169095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086456054183936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169095_aux.witness, PEqualNP.Outside.L_meta_169095_aux.basis, by decide, ?_⟩
  decide +kernel
