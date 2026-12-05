import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170517_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170517_aux

theorem PEqualNP.Outside.L_meta_170517 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (68455538126697459 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170517_aux.witness, PEqualNP.Outside.L_meta_170517_aux.basis, by decide, ?_⟩
  decide +kernel
