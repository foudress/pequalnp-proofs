import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140357_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140357_aux

theorem PEqualNP.Outside.L_meta_140357 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (144865788013750954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140357_aux.witness, PEqualNP.Outside.L_meta_140357_aux.basis, by decide, ?_⟩
  decide +kernel
