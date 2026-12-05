import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167421_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167421_aux

theorem PEqualNP.Outside.L_meta_167421 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463697958076654 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_167421_aux.witness, PEqualNP.Outside.L_meta_167421_aux.basis, by decide, ?_⟩
  decide +kernel
