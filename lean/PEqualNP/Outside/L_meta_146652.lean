import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146652_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146652_aux

theorem PEqualNP.Outside.L_meta_146652 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403900871471344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146652_aux.witness, PEqualNP.Outside.L_meta_146652_aux.basis, by decide, ?_⟩
  decide +kernel
