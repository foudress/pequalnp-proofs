import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160452_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160452_aux

theorem PEqualNP.Outside.L_meta_160452 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15046526356392247296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_160452_aux.witness, PEqualNP.Outside.L_meta_160452_aux.basis, by decide, ?_⟩
  decide +kernel
