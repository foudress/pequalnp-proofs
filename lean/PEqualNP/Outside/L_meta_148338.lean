import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148338_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148338_aux

theorem PEqualNP.Outside.L_meta_148338 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229705894340329471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148338_aux.witness, PEqualNP.Outside.L_meta_148338_aux.basis, by decide, ?_⟩
  decide +kernel
