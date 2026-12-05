import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168612_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168612_aux

theorem PEqualNP.Outside.L_meta_168612 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17654379923930546090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168612_aux.witness, PEqualNP.Outside.L_meta_168612_aux.basis, by decide, ?_⟩
  decide +kernel
