import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155966_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155966_aux

theorem PEqualNP.Outside.L_meta_155966 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070286947123 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_155966_aux.witness, PEqualNP.Outside.L_meta_155966_aux.basis, by decide, ?_⟩
  decide +kernel
