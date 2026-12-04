import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146739_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146739_aux

theorem PEqualNP.Outside.L_meta_146739 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422724145541327360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146739_aux.witness, PEqualNP.Outside.L_meta_146739_aux.basis, by decide, ?_⟩
  decide +kernel
