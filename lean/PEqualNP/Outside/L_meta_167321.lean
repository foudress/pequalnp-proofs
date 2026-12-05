import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167321_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [12, 7]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167321_aux

theorem PEqualNP.Outside.L_meta_167321 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639209398599840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_167321_aux.witness, PEqualNP.Outside.L_meta_167321_aux.basis, by decide, ?_⟩
  decide +kernel
