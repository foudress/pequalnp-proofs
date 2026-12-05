import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140111_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [10, 10]⟩,
    ⟨.or, [3, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140111_aux

theorem PEqualNP.Outside.L_meta_140111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397766405548277521 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_140111_aux.witness, PEqualNP.Outside.L_meta_140111_aux.basis, by decide, ?_⟩
  decide +kernel
