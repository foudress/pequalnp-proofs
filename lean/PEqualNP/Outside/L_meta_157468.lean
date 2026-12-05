import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157468_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [12, 10]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157468_aux

theorem PEqualNP.Outside.L_meta_157468 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12317532928642908400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_157468_aux.witness, PEqualNP.Outside.L_meta_157468_aux.basis, by decide, ?_⟩
  decide +kernel
