import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150903_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150903_aux

theorem PEqualNP.Outside.L_meta_150903 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691090992975820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150903_aux.witness, PEqualNP.Outside.L_meta_150903_aux.basis, by decide, ?_⟩
  decide +kernel
