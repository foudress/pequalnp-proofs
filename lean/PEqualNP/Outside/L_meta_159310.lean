import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159310_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.or, [12, 10]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159310_aux

theorem PEqualNP.Outside.L_meta_159310 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085042865753354240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159310_aux.witness, PEqualNP.Outside.L_meta_159310_aux.basis, by decide, ?_⟩
  decide +kernel
