import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168844_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [11, 3]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168844_aux

theorem PEqualNP.Outside.L_meta_168844 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433233068653281024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168844_aux.witness, PEqualNP.Outside.L_meta_168844_aux.basis, by decide, ?_⟩
  decide +kernel
