import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159389_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [11, 5]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159389_aux

theorem PEqualNP.Outside.L_meta_159389 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069649465344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159389_aux.witness, PEqualNP.Outside.L_meta_159389_aux.basis, by decide, ?_⟩
  decide +kernel
