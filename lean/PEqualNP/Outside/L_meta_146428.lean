import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146428_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146428_aux

theorem PEqualNP.Outside.L_meta_146428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158689623646183424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_146428_aux.witness, PEqualNP.Outside.L_meta_146428_aux.basis, by decide, ?_⟩
  decide +kernel
