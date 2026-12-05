import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161319_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.and, [11, 5]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161319_aux

theorem PEqualNP.Outside.L_meta_161319 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (48027398045696000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_161319_aux.witness, PEqualNP.Outside.L_meta_161319_aux.basis, by decide, ?_⟩
  decide +kernel
