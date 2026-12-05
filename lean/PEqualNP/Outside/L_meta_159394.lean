import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159394_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [12, 2]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159394_aux

theorem PEqualNP.Outside.L_meta_159394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17293822570450145360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159394_aux.witness, PEqualNP.Outside.L_meta_159394_aux.basis, by decide, ?_⟩
  decide +kernel
