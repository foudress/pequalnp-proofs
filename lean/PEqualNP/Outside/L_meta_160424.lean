import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160424_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [5, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160424_aux

theorem PEqualNP.Outside.L_meta_160424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073387376640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_160424_aux.witness, PEqualNP.Outside.L_meta_160424_aux.basis, by decide, ?_⟩
  decide +kernel
