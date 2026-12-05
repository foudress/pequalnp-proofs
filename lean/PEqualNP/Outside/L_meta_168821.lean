import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168821_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.and, [12, 9]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168821_aux

theorem PEqualNP.Outside.L_meta_168821 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445882056593375232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_168821_aux.witness, PEqualNP.Outside.L_meta_168821_aux.basis, by decide, ?_⟩
  decide +kernel
