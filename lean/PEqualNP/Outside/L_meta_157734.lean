import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157734_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157734_aux

theorem PEqualNP.Outside.L_meta_157734 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708893685 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_157734_aux.witness, PEqualNP.Outside.L_meta_157734_aux.basis, by decide, ?_⟩
  decide +kernel
