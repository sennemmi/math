import Machine
namespace BB
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def x59 : Form := Q [i,o,i,o,i,o,i,o,i,o,i,o,i,i,i,i,i]

private theorem trace59_1 : run .r59 460 blankStart =
  ⟨.c, [o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i], o, [i,i,i,i,i,i,i,i,o,i,i,o,i,i,i]⟩ := by
  micro_step

private theorem trace59_2 : run .r59 422 ⟨.c, [o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i], o, [i,i,i,i,i,i,i,i,o,i,i,o,i,i,i]⟩ =
  decode .r59 x59 := by
  unfold x59
  micro_step

theorem entry59 : Entrance .r59 x59 := by
  refine ⟨882, ?_⟩
  rw [run_add .r59 460 422,
      trace59_1,
      trace59_2]

def x73 : Form := Q [i,i,o,i,o,i,o,i,o,i,o,i,o,i,o,i,o,i,o,i,o,i,o,i,i,o,o,i,o,i,o,i,o,o,o]

private theorem trace73_1 : run .r73 460 blankStart =
  ⟨.a, [i,i,i,i,i,o,i,i,o,i,i,i,i,i,i,i,i,i,i,i,i,i,i,o,i,i,i], o, [o,o,i,o,i,o,o,o,i]⟩ := by
  micro_step

private theorem trace73_2 : run .r73 460 ⟨.a, [i,i,i,i,i,o,i,i,o,i,i,i,i,i,i,i,i,i,i,i,i,i,i,o,i,i,i], o, [o,o,i,o,i,o,o,o,i]⟩ =
  ⟨.e, [o,i,i,i,i,i,i,i,i,o,i,i,o,i,i,o,i,i,o,i,i,i,i,i,i], o, [i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ := by
  micro_step

private theorem trace73_3 : run .r73 460 ⟨.e, [o,i,i,i,i,i,i,i,i,o,i,i,o,i,i,o,i,i,o,i,i,i,i,i,i], o, [i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ =
  ⟨.b, [o,i,i,i,i,i,i,i,i,i,i,i,o,i,i,i,i,i,o,i,i,o,i,i,o,i,i,i,i,i,i], o, [i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ := by
  micro_step

private theorem trace73_4 : run .r73 460 ⟨.b, [o,i,i,i,i,i,i,i,i,i,i,i,o,i,i,i,i,i,o,i,i,o,i,i,o,i,i,i,i,i,i], o, [i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ =
  ⟨.d, [i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,o,i,i,i,i,i,i,i,i,o,i,i,i,i,i,i,i,i,o,i,i,i,i,i,i], i, [o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ := by
  micro_step

private theorem trace73_5 : run .r73 460 ⟨.d, [i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,o,i,i,i,i,i,i,i,i,o,i,i,i,i,i,i,i,i,o,i,i,i,i,i,i], i, [o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ =
  ⟨.e, [i,i,i,o,i,i,o,i,i,o,i,i,o,i,i,i,i,i,i,i,i,i,i,i,o,i,i,i,i,i,i], i, [o,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ := by
  micro_step

private theorem trace73_6 : run .r73 460 ⟨.e, [i,i,i,o,i,i,o,i,i,o,i,i,o,i,i,i,i,i,i,i,i,i,i,i,o,i,i,i,i,i,i], i, [o,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ =
  ⟨.a, [i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,i,i,i,i,i,i,o,i,i,i,i,i,i,i,i,i,i,i,o,i,i,i,i,i,i], i, [o,o,o,i,o,i,o,o,o,i]⟩ := by
  micro_step

private theorem trace73_7 : run .r73 460 ⟨.a, [i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,i,i,i,i,i,i,o,i,i,i,i,i,i,i,i,i,i,i,o,i,i,i,i,i,i], i, [o,o,o,i,o,i,o,o,o,i]⟩ =
  ⟨.a, [i,i,o,i,i,i,i,i,o,i,i,i,i,i,i,i,i,i,i,i,i,i,i,o,i,i,o,i,i,i,i,i,i,i,i,o,i,i,o,i,i,o,i,i,o,i,i,i], i, [o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ := by
  micro_step

private theorem trace73_8 : run .r73 460 ⟨.a, [i,i,o,i,i,i,i,i,o,i,i,i,i,i,i,i,i,i,i,i,i,i,i,o,i,i,o,i,i,i,i,i,i,i,i,o,i,i,o,i,i,o,i,i,o,i,i,i], i, [o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ =
  ⟨.e, [i,i,o,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,o,i,i,i,i,i,o,i,i,o,i,i,o,i,i,i], o, [o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ := by
  micro_step

private theorem trace73_9 : run .r73 460 ⟨.e, [i,i,o,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,o,i,i,i,i,i,o,i,i,o,i,i,o,i,i,i], o, [o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ =
  ⟨.a, [i,i,i,i,i,o,i,i,o,i,i,i,i,i,i,i,i,o,i,i,o,i,i,i,i,i,o,i,i,o,i,i,o,i,i,i], o, [o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ := by
  micro_step

private theorem trace73_10 : run .r73 460 ⟨.a, [i,i,i,i,i,o,i,i,o,i,i,i,i,i,i,i,i,o,i,i,o,i,i,i,i,i,o,i,i,o,i,i,o,i,i,i], o, [o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ =
  ⟨.d, [i,i,i,i,i,o,i,i,i,i,i,o,i,i,o,i,i,o,i,i,i,i,i,o,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,o,i,i,o,i,i,i], i, [o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ := by
  micro_step

private theorem trace73_11 : run .r73 460 ⟨.d, [i,i,i,i,i,o,i,i,i,i,i,o,i,i,o,i,i,o,i,i,i,i,i,o,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,o,i,i,o,i,i,i], i, [o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ =
  ⟨.e, [o,i,i,i,i,i,i,i,i,o,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,o,i,i,o,i,i,i], o, [i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,i,o,o,o,i]⟩ := by
  micro_step

private theorem trace73_12 : run .r73 455 ⟨.e, [o,i,i,i,i,i,i,i,i,o,i,i,o,i,i,i,i,i,o,i,i,i,i,i,o,i,i,o,i,i,o,i,i,i], o, [i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,i,o,o,o,i]⟩ =
  decode .r73 x73 := by
  unfold x73
  micro_step

theorem entry73 : Entrance .r73 x73 := by
  refine ⟨5515, ?_⟩
  rw [run_add .r73 460 5055,
      trace73_1,
      run_add .r73 460 4595,
      trace73_2,
      run_add .r73 460 4135,
      trace73_3,
      run_add .r73 460 3675,
      trace73_4,
      run_add .r73 460 3215,
      trace73_5,
      run_add .r73 460 2755,
      trace73_6,
      run_add .r73 460 2295,
      trace73_7,
      run_add .r73 460 1835,
      trace73_8,
      run_add .r73 460 1375,
      trace73_9,
      run_add .r73 460 915,
      trace73_10,
      run_add .r73 460 455,
      trace73_11,
      trace73_12]

def x348 : Form := Q [i,o,i,o,i,o,i,o,i,o,i,o,i,o,i,i,i,i,i]

private theorem trace348_1 : run .r348 460 blankStart =
  ⟨.e, [i,i,o,i,i,o,i,i,o,i,i,i], o, [o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ := by
  micro_step

private theorem trace348_2 : run .r348 460 ⟨.e, [i,i,o,i,i,o,i,i,o,i,i,i], o, [o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ =
  ⟨.d, [i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,i,i,i,o,i,i,i,i,i,i,i,i,i], o, [o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ := by
  micro_step

private theorem trace348_3 : run .r348 203 ⟨.d, [i,i,i,i,i,o,i,i,i,i,i,o,i,i,i,i,i,i,i,i,o,i,i,i,i,i,i,i,i,i], o, [o,o,i,o,i,o,o,o,i,o,i,o,o,o,i,o,i,o,o,o,i]⟩ =
  decode .r348 x348 := by
  unfold x348
  micro_step

theorem entry348 : Entrance .r348 x348 := by
  refine ⟨1123, ?_⟩
  rw [run_add .r348 460 663,
      trace348_1,
      run_add .r348 460 203,
      trace348_2,
      trace348_3]

end BB

