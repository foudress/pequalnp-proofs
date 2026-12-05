import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150515_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150515_aux

theorem PEqualNP.Outside.L_meta_150515 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376374298724007695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150515_aux.witness, PEqualNP.Outside.L_meta_150515_aux.basis, by decide, ?_⟩
  decide +kernel
